-- Prove2me | Theorems.hex_82.hex_55.Thm_GlobalTheory_CompanionTheory_Sa2Prod_tendsto_truncHA
-- name    : GlobalTheory.CompanionTheory.Sa2Prod.tendsto_truncHA
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:12:46.070678+00:00
-- url     : https://prove2.me/theorems/8255a76a-0e1d-5e4c-8299-86b06fbef1b3
-- title:
--   Sa2 Prod: tendsto trunc HA
-- statement:
--   The Sa2 Prod construction uses the tendsto trunc HA property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PlaneStrongApproxProduct.lean#L242-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PlaneStrongApproxProduct.lean#L242-L254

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

theorem GlobalTheory.CompanionTheory.Sa2Prod.tendsto_truncHA (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
    (d : Finset (HeightOneSpectrum (𝓞 F)) → AF F)
    (hd : ∀ T, IsPlacesIdem (Finset.univ : Finset (InfinitePlace F)) T (d T))
    (hi : ∀ T, algebraMap (AF F) (AF F ⊗[F] E) (d T) * algebraMap (AF F) (AF F ⊗[F] E) (d T) =
      algebraMap (AF F) (AF F ⊗[F] E) (d T)) (g : HA (AF F) σ J) :
    Tendsto (fun T => truncHA σ J (hi T) g) atTop (nhds g) := by sorry
