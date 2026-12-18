-- Prove2me | Theorems.hex_c7.hex_d8.Thm_GlobalTheory_Mem_R3_Rw_OmExt_levOver_cast
-- name    : GlobalTheory.Mem.R3.Rw.OmExt.levOver_cast
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T12:01:31.437161+00:00
-- url     : https://prove2.me/theorems/c7d81786-622b-58b6-b4d5-f9222ad46374
-- title:
--   Om Ext: lev Over cast
-- statement:
--   The Om Ext construction uses the lev Over cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsOmPinsLev.lean#L58-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsOmPinsLev.lean#L58-L73

import Mathlib
import Definitions.hex_ee.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsBaseEnlargementFixedCoefFieldOfCoeffEnlargemen
import Definitions.hex_22.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CrdOver
import Definitions.hex_ad.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsReferenceTupleThetaComparisonNormalisedDat
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOmPinsLev
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr
open Formalism.IndefR.FWT Formalism.L2.Pj GlobalTheory.RealGeo
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Rw.OmExt
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}

theorem GlobalTheory.Mem.R3.Rw.OmExt.levOver_cast {S₁ S₂ : Finset (HeightOneSpectrum (𝓞 D.host.E))} {Pg₁ Pg₂ : Finset (Formalism.L2.DIV.Pl D.host.E)}
    {β₁ β₂ : ∀ i, GL (Fin (Wc D i).rank) (EAf D)}
    {e₁ : Formalism.L2.Col.G0 D.host.E S₁ D.R.r ≃* G0 Pg₁ D.R.r} {e₂ : Formalism.L2.Col.G0 D.host.E S₂ D.R.r ≃* G0 Pg₂ D.R.r}
    {H₁ H₂ : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {l₁ : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H₁} {l₂ : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H₂}
    {Dw₁ : ℕ → ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H₁} {Dw₂ : ℕ → ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H₂}
    {ι₁ : ∀ j : ℕ, (Dw₁ j).La →ₗ[𝓞 D.host.E] (Fin D.R.r → D.host.E)}
    {ι₂ : ∀ j : ℕ, (Dw₂ j).La →ₗ[𝓞 D.host.E] (Fin D.R.r → D.host.E)}
    (hS : S₂ = S₁) (hP : HEq Pg₂ Pg₁) (hβ : HEq β₂ β₁) (he : HEq e₂ e₁) (hH : HEq H₂ H₁) (hl : HEq l₂ l₁) (hD : HEq Dw₂ Dw₁)
    (hι : HEq ι₂ ι₁)
    (lev₁ : ∀ i : Fin D.R.m, Formalism.L2.Col.G0 D.host.E S₁ D.R.r → (Dw₁ ((i : ℕ) + 1)).La →ₗ[𝓞 D.host.E] (Dw₁ ((i : ℕ) + 1)).La)
    (h : ∀ i, LevOver D i Pg₁ β₁ e₁ l₁ Dw₁ ι₁ (lev₁ i)) :
    ∃ lev₂ : ∀ i : Fin D.R.m, Formalism.L2.Col.G0 D.host.E S₂ D.R.r → (Dw₂ ((i : ℕ) + 1)).La →ₗ[𝓞 D.host.E] (Dw₂ ((i : ℕ) + 1)).La,
      (∀ i, LevOver D i Pg₂ β₂ e₂ l₂ Dw₂ ι₂ (lev₂ i)) ∧ ∀ i i' : Fin D.R.m, (i : ℕ) = i' → HEq (lev₂ i') (lev₁ i) := by sorry
