-- Prove2me | Theorems.hex_c7.hex_31.Thm_GlobalTheory_MtIn_lvlForm_adelic_basis
-- name    : GlobalTheory.MtIn.lvlForm_adelic_basis
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:04:13.809483+00:00
-- url     : https://prove2.me/theorems/c731a9af-6d7e-54ed-a3d1-de4d14a526e0
-- title:
--   Mt In: lvl Form adelic basis
-- statement:
--   The Mt In construction uses the lvl Form adelic basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExtLvlFormMemCutSp.lean#L290-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExtLvlFormMemCutSp.lean#L290-L294

import Mathlib
import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DatVtEq
import Definitions.hex_a8.hex_9c.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_4d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtLvlFormMemCutSp
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.MtIn
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MtIn

theorem GlobalTheory.MtIn.lvlForm_adelic_basis : ∀ (G Γ W K : Type) [Group G] [Group Γ] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [Field K] [NumberField K] [StarRing K] (ι : Γ →* G) (S : CSD K) (σ : K →+* ℂ) (ρ : Γ →* Module.End ℂ W) (J : Subgroup G) (χ : J →* ℂˣ) (pres : Bridge.ClassPres ι S σ ρ J χ) (Q : Subgroup G) (ch : Q →* ℂˣ) (G₀ : Type) [Group G₀] [Fintype G₀] (act : Representation K G₀ S.Forms) (tie : Bridge.ActTie ι pres Q ch act) (P : Subgroup G₀) (ψ : P →* Kˣ), (LinearIndependent ℂ fun a => pres.ext (lvlForm S act P ψ (Pi.single a 1)).1) ∧ Submodule.span ℂ (Set.range fun a => pres.ext (lvlForm S act P ψ (Pi.single a 1)).1) = cutSp ι ρ J χ Q ch tie.red P ((Units.map σ.toMonoidHom).comp ψ) ∧ (∀ F ∈ cutSp ι ρ J χ Q ch tie.red P ((Units.map σ.toMonoidHom).comp ψ), (∀ c, F (pres.y c) ∈ Set.range pres.coef) → ∃ x, F = pres.ext (lvlForm S act P ψ x).1) ∧ (∀ x, x ∈ S.lvlNab act P ψ ↔ ∀ c, (lvlForm S act P ψ x).1 c ∈ S.Nab c) ∧ (∀ (f : S.Forms) c, pres.ext f.1 (pres.y c) = pres.coef (f.1 c)) ∧ Function.Injective pres.coef := by sorry
