-- Prove2me | Theorems.hex_7b.hex_44.Thm_GlobalTheory_CompanionTheory_RgEisBInt_nuCM_eqv
-- name    : GlobalTheory.CompanionTheory.RgEisBInt.nuCM_eqv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T18:53:26.817203+00:00
-- url     : https://prove2.me/theorems/7b446518-5e1e-5015-b863-16aefbf65901
-- title:
--   Rg Eis BInt: nu CM eqv
-- statement:
--   The Rg Eis BInt construction uses the nu CM eqv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdeleMapMemIntAdIff.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdeleMapMemIntAdIff.lean#L46-L48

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

theorem GlobalTheory.CompanionTheory.RgEisBInt.nuCM_eqv (x : 𝔸[F]) : eqv F E (nuCM F E x) = adeleMap F E x := by sorry
