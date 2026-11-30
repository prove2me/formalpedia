-- Prove2me | Theorems.hex_c1.hex_b3.Thm_GlobalTheory_CompanionTheory_Sa2Prod_tendsto_adele
-- name    : GlobalTheory.CompanionTheory.Sa2Prod.tendsto_adele
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:13:40.244424+00:00
-- url     : https://prove2.me/theorems/c1b3ef69-45da-5805-9c8c-8c8e5b0009d1
-- title:
--   Sa2 Prod: tendsto adele
-- statement:
--   The Sa2 Prod construction uses the tendsto adele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PlaneStrongApproxProduct.lean#L160-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PlaneStrongApproxProduct.lean#L160-L172

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxProduct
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

theorem GlobalTheory.CompanionTheory.Sa2Prod.tendsto_adele (d : Finset (HeightOneSpectrum (𝓞 F)) → AF F)
    (hd : ∀ T, IsPlacesIdem (Finset.univ : Finset (InfinitePlace F)) T (d T)) (a : AF F) :
    Tendsto (fun T => d T * a) atTop (nhds a) := by sorry
