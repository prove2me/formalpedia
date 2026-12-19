-- Prove2me | Theorems.hex_83.hex_c0.Thm_GlobalTheory_Ord2_vanishOrdL_of_zetaUr
-- name    : GlobalTheory.Ord2.vanishOrdL_of_zetaUr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T06:52:28.56413+00:00
-- url     : https://prove2.me/theorems/83c03e08-58cf-536d-9dfc-79272fd98c88
-- title:
--   Ord2: vanish Ord L of zeta Ur
-- statement:
--   The Ord2 construction uses the vanish Ord L of zeta Ur property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/VanishOrdLOfZetaUr.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/VanishOrdLOfZetaUr.lean#L20-L25

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_99.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_VanishOrdL
import Definitions.hex_5b.hex_ba.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ZetaUr
import Definitions.hex_d3.hex_f6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_KatoConj
import Definitions.hex_c3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocPublishedOfLitCoh
import Definitions.hex_aa.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsOrdinaryNormalFormUnramifiedSourceStatement
import Definitions.hex_c6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VanishOrdLOfZetaUr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2

theorem GlobalTheory.Ord2.vanishOrdL_of_zetaUr : GlobalTheory.Mem.LiteralAutomorphy.LitCoh → ZetaUr → VanishOrdL := by sorry
