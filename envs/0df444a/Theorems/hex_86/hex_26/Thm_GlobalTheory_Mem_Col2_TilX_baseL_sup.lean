-- Prove2me | Theorems.hex_86.hex_26.Thm_GlobalTheory_Mem_Col2_TilX_baseL_sup
-- name    : GlobalTheory.Mem.Col2.TilX.baseL_sup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:05:17.079179+00:00
-- url     : https://prove2.me/theorems/86267ccf-7b69-5315-9517-f678ffd1436a
-- title:
--   Til X: base L sup
-- statement:
--   The Til X construction uses the base L sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermitianFormLastCoordinateUniformizerVectorSelf.lean#L1038-L1080
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermitianFormLastCoordinateUniformizerVectorSelf.lean#L1038-L1080

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_cd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoordsStatement
import Definitions.hex_45.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnsPeriodMapDatumOkAndOverLevelPrime
import Definitions.hex_dd.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtMCastSuccLast
import Definitions.hex_bf.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValDetSubOneLt
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_9c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteOrbitsOfFiniteFibres
import Definitions.hex_9f.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormLastCoordinateUniformizerVectorSelf
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TilX
variable {B : Base} {X : PreX B.toPre}

theorem GlobalTheory.Mem.Col2.TilX.baseL_sup (u : B.Word) {Lb : Submodule (𝓞 B.host.E) (Fin (B.R.N B.R.m) → B.host.E)}
    {Lb' : Submodule (𝓞 B.host.E) (Fin (B.R.N B.R.m - 1) → B.host.E)}
    (h : ∀ x, x ∈ Lb ↔ x ∈ baseL B (B.R.N B.R.m) (X.piT u)) (h' : ∀ x, x ∈ Lb' ↔ x ∈ baseL B (B.R.N B.R.m - 1) 1)
    (f : (Fin (B.R.N B.R.m - 1) → B.host.E) →ₗ[B.host.E] (Fin (B.R.N B.R.m) → B.host.E))
    (hf : ∀ x j, f x j = if h : j.1 < B.R.N B.R.m - 1 then x ⟨j.1, h⟩ else 0) :
    Lb = Lb'.map (f.restrictScalars (𝓞 B.host.E)) ⊔ Submodule.span (𝓞 B.host.E) {z0v B X u} := by sorry
