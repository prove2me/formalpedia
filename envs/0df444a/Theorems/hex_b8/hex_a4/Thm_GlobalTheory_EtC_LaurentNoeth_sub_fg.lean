-- Prove2me | Theorems.hex_b8.hex_a4.Thm_GlobalTheory_EtC_LaurentNoeth_sub_fg
-- name    : GlobalTheory.EtC.LaurentNoeth.sub_fg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:41:56.375298+00:00
-- url     : https://prove2.me/theorems/b8a41ae6-1f5c-51d1-8e56-5ecb20222570
-- title:
--   Laurent Noeth: sub fg
-- statement:
--   The Laurent Noeth construction uses the sub fg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaurentCohomologyVanishingOfNoetherianHenselian.lean#L120-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaurentCohomologyVanishingOfNoetherianHenselian.lean#L120-L120

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_62.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyTwistedFilteredColimitContinuityStatement
import Definitions.hex_bc.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianShFactorStatement
import Definitions.hex_81.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentCohomologyVanishingOfNoetherianHenselian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.LaurentNoeth
attribute [local instance] Classical.propDecidable
variable {A : Type} [CommRing A]

theorem GlobalTheory.EtC.LaurentNoeth.sub_fg (u : A) (s : Finset A) : (sub u s).FG := by sorry
