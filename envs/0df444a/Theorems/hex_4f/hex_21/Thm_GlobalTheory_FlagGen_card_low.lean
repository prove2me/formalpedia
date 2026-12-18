-- Prove2me | Theorems.hex_4f.hex_21.Thm_GlobalTheory_FlagGen_card_low
-- name    : GlobalTheory.FlagGen.card_low
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:28:37.873037+00:00
-- url     : https://prove2.me/theorems/4f216954-5d6b-5107-9ef1-c19f3ee7c0d6
-- title:
--   Flag Gen: card low
-- statement:
--   The Flag Gen construction uses the card low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LowEquivSigma.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LowEquivSigma.lean#L17-L20

import Mathlib
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_28.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpMapResMap
import Definitions.hex_f5.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowEquivSigma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.FlagGen
set_option autoImplicit false
open GlobalTheory GlobalTheory.FlagGen

theorem GlobalTheory.FlagGen.card_low (m : ℕ) : Fintype.card (Low m) = m.choose 2 := by sorry
