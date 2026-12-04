-- Prove2me | Theorems.hex_d8.hex_12.Thm_P2M_GlobalTheory_RayTopGalois_inInertia_iff__a734a8b1dae6
-- name    : P2M_GlobalTheory_RayTopGalois_inInertia_iff__a734a8b1dae6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:27:27.67802+00:00
-- url     : https://prove2.me/theorems/d812ba69-7aa3-5dfc-86df-75ccc18ba9f1
-- title:
--   P2 M Global Theory Ray Top Galois in Inertia iff  a734a8b1dae6: P2 M Global Theory Ray Top Galois in Inertia iff  a734a8b1dae6
-- statement:
--   The P2 M Global Theory Ray Top Galois in Inertia iff  a734a8b1dae6 construction uses the P2 M Global Theory Ray Top Galois in Inertia iff  a734a8b1dae6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsGaloisOfIsRayFieldTop.lean#L78-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsGaloisOfIsRayFieldTop.lean#L78-L80

import Mathlib
import Definitions.hex_a2.hex_2d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsPrincipalMapOfAlgHom_99e15ce9d6e304c2
import Definitions.hex_21.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemConnectedComponentOfOneOfPos
import Definitions.hex_ba.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsGaloisOfIsRayFieldTop
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open NumberField IsDedekindDomain GlobalTheory.NT GlobalTheory.Mem.Fld GlobalTheory.Published
open GlobalTheory GlobalTheory.RayTopGalois
variable {K K' N : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Field N] [NumberField N]
  [Algebra K N] [Algebra K' N] (s : K ≃+* K') (hs : ∀ x, algebraMap K' N (s x) = algebraMap K N x)
omit [NumberField K] [NumberField K'] [NumberField N]

theorem P2M_GlobalTheory_RayTopGalois_inInertia_iff__a734a8b1dae6 (𝔭 : HeightOneSpectrum (𝓞 K)) (σ : N ≃ₐ[K] N) :
    InInertia N (primeEquiv s 𝔭) (autEquiv s hs σ) ↔ InInertia N 𝔭 σ := by sorry

alias «GlobalTheory».«RayTopGalois».«inInertia_iff'» := P2M_GlobalTheory_RayTopGalois_inInertia_iff__a734a8b1dae6
