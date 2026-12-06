-- Prove2me | Theorems.hex_66.hex_09.Thm_GlobalTheory_CompanionTheory_RgEisBInt_bInt
-- name    : GlobalTheory.CompanionTheory.RgEisBInt.bInt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T18:53:44.309811+00:00
-- url     : https://prove2.me/theorems/6609376d-316f-59e3-9973-20990193397f
-- title:
--   Rg Eis BInt: b Int
-- statement:
--   The Rg Eis BInt construction uses the b Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdeleMapMemIntAdIff.lean#L50-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdeleMapMemIntAdIff.lean#L50-L55

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_4f.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdeleMapMemIntAdIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped NumberField.AdeleRing TensorProduct
open PositivityTheory.RgEis PositivityTheory.RgEis.So GroundTheory.Global GroundTheory.Global.AdeleBaseChange GroundTheory.Automorphic.Reduction
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisBInt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.RgEisBInt.bInt : BInt := by sorry
