-- Prove2me | Theorems.hex_81.hex_f4.Thm_GlobalTheory_LatLocGlob_mem_of_forall_locLat
-- name    : GlobalTheory.LatLocGlob.mem_of_forall_locLat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:56:10.441466+00:00
-- url     : https://prove2.me/theorems/81f4c577-1351-454a-80a3-cdaf0ecf94ec
-- title:
--   Lat Loc Glob: mem of forall loc Lat
-- statement:
--   The Lat Loc Glob construction uses the mem of forall loc Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AdelicLatticeCompletionLocalGlobal.lean#L43-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AdelicLatticeCompletionLocalGlobal.lean#L43-L53

import Mathlib
import Definitions.hex_42.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OverLatticeIffSelfDualOverBase
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_ec.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsGeneratorsMemCompletedLatticeIffStatement
import Definitions.hex_a3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicLatticeCompletionLocalGlobal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection
open scoped TensorProduct
open GlobalTheory GlobalTheory.LatLocGlob
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {k : ℕ}

theorem GlobalTheory.LatLocGlob.mem_of_forall_locLat (Λ : Submodule (𝓞 E) (Fin k → E)) (hΛ : Module.Finite (𝓞 E) Λ)
    (hspan : Submodule.span E (Λ : Set (Fin k → E)) = ⊤) (x : Fin k → E)
    (hx : ∀ v : HeightOneSpectrum (𝓞 F),
      (fun i => inclE (F := F) (v.adicCompletion F) (x i)) ∈ locLat v Λ) : x ∈ Λ := by sorry
