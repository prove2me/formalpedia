-- Prove2me | Theorems.hex_8a.hex_21.Thm_UpperTheory_TP_K_locUnit_exists_diff_notMem
-- name    : UpperTheory.TP.K.locUnit_exists_diff_notMem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:42:34.468821+00:00
-- url     : https://prove2.me/theorems/8a217d76-9fac-5eb3-b8f6-14f0843c9358
-- title:
--   K: loc Unit exists diff not Mem
-- statement:
--   The K construction uses the loc Unit exists diff not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/LocUnit.lean#L51-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/LocUnit.lean#L51-L71

import Definitions.hex_5a.hex_07.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_LdExOfLeaves
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_ad.hex_b2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsLocUnit
import Definitions.hex_8d.hex_3d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_LocUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem UpperTheory.TP.K.locUnit_exists_diff_notMem (hu : Algebra.Unramified (𝓞 F) (𝓞 E)) {ξ : E} (hξ : ξ ≠ 0) (hσξ : σ ξ = -ξ)
    (w : Ideal (𝓞 E)) (hw : w ≠ ⊤) :
    ∃ x : 𝓞 E, x - RingOfIntegers.mapRingHom (σ : E →+* E) x ∉ w := by sorry
