-- Prove2me | Theorems.hex_d2.hex_89.Thm_GlobalTheory_CompanionTheory_SaGen_Supp_idem_empty
-- name    : GlobalTheory.CompanionTheory.SaGen.Supp.idem_empty
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:29:57.226134+00:00
-- url     : https://prove2.me/theorems/d2893f57-c9fb-4eb9-b3e2-07cd644c00d0
-- title:
--   Supp: idem empty
-- statement:
--   The Supp construction uses the idem empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SpecialUnitarySupportProduct.lean#L82-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SpecialUnitarySupportProduct.lean#L82-L88

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_2c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxProduct
import Definitions.hex_4b.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpecialUnitarySupportProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.Supp
open GlobalTheory.CompanionTheory.Sa2Prod
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.SaGen.Supp.idem_empty {a : AF F} (ha : IsPlacesIdem (∅ : Finset (InfinitePlace F))
    (∅ : Finset (HeightOneSpectrum (𝓞 F))) a) : a = 0 := by sorry
