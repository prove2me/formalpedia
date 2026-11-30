-- Prove2me | Theorems.hex_7f.hex_aa.Thm_GlobalTheory_ToricDenomBridge_two_dvd_discr_host
-- name    : GlobalTheory.ToricDenomBridge.two_dvd_discr_host
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:03:02.683398+00:00
-- url     : https://prove2.me/theorems/7faa8e36-825b-59c0-b859-9ee98da0e371
-- title:
--   Toric Denom Bridge: two dvd discr host
-- statement:
--   The Toric Denom Bridge construction uses the two dvd discr host property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ClassTermBoundBetaOfToricDenominator.lean#L93-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ClassTermBoundBetaOfToricDenominator.lean#L93-L93

import Mathlib
import Definitions.hex_78.hex_e3.Def_Development_AutomorphicArithmetic_WeightCongruences_ProdCMTypeEmbeddingsRootOfUnityEqOne
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_3b.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BoundedDenominatorsOfBeta
import Definitions.hex_53.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_VpBounds
import Definitions.hex_7d.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ClassTermBoundBetaOfToricDenominator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds
open GlobalTheory GlobalTheory.ToricDenomBridge
variable {R : Ranks} (H : Host R)

theorem GlobalTheory.ToricDenomBridge.two_dvd_discr_host : (2 : ℤ) ∣ discr H.E := by sorry
