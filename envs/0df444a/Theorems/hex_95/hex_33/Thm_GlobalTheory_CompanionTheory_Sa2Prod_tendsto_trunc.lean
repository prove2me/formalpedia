-- Prove2me | Theorems.hex_95.hex_33.Thm_GlobalTheory_CompanionTheory_Sa2Prod_tendsto_trunc
-- name    : GlobalTheory.CompanionTheory.Sa2Prod.tendsto_trunc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:12:41.708764+00:00
-- url     : https://prove2.me/theorems/9533155f-4ad5-57fa-b527-349a7072d9c9
-- title:
--   Sa2 Prod: tendsto trunc
-- statement:
--   The Sa2 Prod construction uses the tendsto trunc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PlaneStrongApproxProduct.lean#L193-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PlaneStrongApproxProduct.lean#L193-L204

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxProduct
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 Filter
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Sa2Prod
open GlobalTheory.Published.StrongApprox
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.Sa2Prod.tendsto_trunc {M : ℕ} (d : Finset (HeightOneSpectrum (𝓞 F)) → AF F)
    (hd : ∀ T, IsPlacesIdem (Finset.univ : Finset (InfinitePlace F)) T (d T))
    (A : Matrix (Fin M) (Fin M) (AF F ⊗[F] E)) :
    Tendsto (fun T => trunc (algebraMap (AF F) (AF F ⊗[F] E) (d T)) A) atTop (nhds A) := by sorry
