-- Prove2me | Theorems.hex_79.hex_8c.Thm_LateralTheory_E_LeafA6suppPf_LeafA6supp_of
-- name    : LateralTheory.E.LeafA6suppPf.LeafA6supp_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:46:29.975844+00:00
-- url     : https://prove2.me/theorems/798ce0a8-6dbb-59a0-b20a-7af0a13381e2
-- title:
--   Leaf A6supp Pf: Leaf A6supp of
-- statement:
--   The Leaf A6supp Pf construction uses the Leaf A6supp of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSupport.lean#L32-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSupport.lean#L32-L52

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_88.hex_75.Def_Development_EtaleCohomology_EtaleSheaves_LeafSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafA6suppPf

theorem LateralTheory.E.LeafA6suppPf.LeafA6supp_of (h1 : LeafAWSpec) (h2 : LeafRepVanish) (h3 : LeafCochainVanish) : LateralTheory.E.D2.LeafA6supp := by sorry
