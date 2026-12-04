-- Prove2me | Theorems.hex_ca.hex_46.Thm_GlobalTheory_LevelIndex_exists_glue
-- name    : GlobalTheory.LevelIndex.exists_glue
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:24:46.706493+00:00
-- url     : https://prove2.me/theorems/ca465aef-d8ea-5b28-b391-d9eba9b5a349
-- title:
--   Level Index: exists glue
-- statement:
--   The Level Index construction uses the exists glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LocalLevelRelIndexAtLevelPrimeSelfDual.lean#L265-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LocalLevelRelIndexAtLevelPrimeSelfDual.lean#L265-L275

import Mathlib
import Definitions.hex_4c.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualStabiliserIndex
import Definitions.hex_6b.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SplittingProjection
import Definitions.hex_93.hex_80.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuedAlgebraMapLtOneIff
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_f8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsFrameCm
import Definitions.hex_6d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexConjLevelVL
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff
import Definitions.hex_04.hex_93.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RingEquivAdicCompletionMemIntegersIff
import Definitions.hex_5d.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemIntVIffOfSplitting
import Definitions.hex_ca.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitStabGLIffMemRange
import Definitions.hex_f3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexCongPre
import Definitions.hex_ec.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsUnitriGlEquiv
import Definitions.hex_96.hex_91.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StabilizerIndex
import Definitions.hex_e8.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMemProjEqOnFinset
import Definitions.hex_03.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalLevelRelIndexAtLevelPrimeSelfDual
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_e7.hex_2b.Thm_GlobalTheory_Mass_Genus_exists_glue
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.MainNotions.StandardLattice
open scoped TensorProduct
open GlobalTheory GlobalTheory.LevelIndex
open GlobalTheory.IndefiniteRowSideFullHecke.SelfDualStabiliserIndex GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] (sp : Spaces R F E)
variable {sp}
variable {gp : Fin 2 → ℕ}
    {ι : Type} [Fintype ι] {hc : ι → HCParam R} {C : ColumnChain R ι hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V} (L : ColLevel R F E sp gp C A clsLat)

theorem GlobalTheory.LevelIndex.exists_glue (v : HeightOneSpectrum (𝓞 F))
    (x : GL (Fin R.k) (E ⊗[F] v.adicCompletion F))
    (hx : x ∈ UPts sp.cm.sig sp.gram0 (v.adicCompletion F)) :
    ∃ g ∈ UPts sp.cm.sig sp.gram0 (FiniteAdeleRing (𝓞 F) F),
      bc (prV (E := E) v) g = x ∧ ∀ w, w ≠ v → bc (prV (E := E) w) g = 1 := by sorry
