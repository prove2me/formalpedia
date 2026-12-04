-- Prove2me | Theorems.hex_4a.hex_d7.Thm_GlobalTheory_Mem_Col2_TC_functional_of_reindex
-- name    : GlobalTheory.Mem.Col2.TC.functional_of_reindex
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:45:58.303108+00:00
-- url     : https://prove2.me/theorems/4ad75470-ce8f-5025-8ade-c9cd5409624f
-- title:
--   TC: functional of reindex
-- statement:
--   The TC construction uses the functional of reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepZeroLevelTypePrimeOrientationFramesFunctiona.lean#L84-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepZeroLevelTypePrimeOrientationFramesFunctiona.lean#L84-L113

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_cd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoordsStatement
import Definitions.hex_27.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFunctionalChartLastStepClasses
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_37.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ActsBySameIntegerStatement
import Definitions.hex_e0.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalDualEqAddSpanStatement
import Definitions.hex_76.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryCarryDualStatement
import Definitions.hex_61.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroLevelTypePrimeOrientationFramesFunctiona
import Theorems.hex_32.hex_db.Thm_GlobalTheory_IsSymplecticBasis_reindex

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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC
open scoped TensorProduct

theorem GlobalTheory.Mem.Col2.TC.functional_of_reindex {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →+* E) (w : HeightOneSpectrum (𝓞 F)) {a b : ℕ} (h : a = b)
    (J : Matrix (Fin a) (Fin a) E) (J' : Matrix (Fin b) (Fin b) E) (hJ : J' = J.reindex (finCongr h) (finCongr h))
    (L : Submodule (𝓞 E) (Fin a → E)) (L' : Submodule (𝓞 E) (Fin b → E)) (hL : L' = reL h L)
    {B : Type} [AddCommGroup B] [Module (intV E w) B]
    (g' : latS (F := F) (w.adicCompletion F) (intV E w) (Submodule.span (𝓞 E) (dualSet σ J' L')) →ₗ[intV E w] B)
    (hne : g' ≠ 0) (hz : ∀ x, x.1 ∈ latS (F := F) (w.adicCompletion F) (intV E w) L' → g' x = 0) :
    ∃ g : latS (F := F) (w.adicCompletion F) (intV E w) (Submodule.span (𝓞 E) (dualSet σ J L)) →ₗ[intV E w] B,
      g ≠ 0 ∧ (∀ x, x.1 ∈ latS (F := F) (w.adicCompletion F) (intV E w) L → g x = 0) ∧
      ∀ (y : GL (Fin a) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) (y' : GL (Fin b) (E ⊗[F] FiniteAdeleRing (𝓞 F) F))
        (z : Fin a → E) (z' : Fin b → E) t, y' = reGL h _ y → z' = reV h E z →
        (bc (prV (E := E) w) y).1 *ᵥ t.1 = (fun i => inclE (F := F) (w.adicCompletion F) (z i)) →
        ∃ hz : ((bc (prV (E := E) w) y')⁻¹).1 *ᵥ
            (fun i => inclE (F := F) (w.adicCompletion F) (z' i)) ∈
          latS (F := F) (w.adicCompletion F) (intV E w) (Submodule.span (𝓞 E) (dualSet σ J' L')),
          g' ⟨_, hz⟩ = g t := by sorry
