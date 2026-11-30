-- Prove2me | Theorems.hex_92.hex_05.Thm_GroundTheory_Global_Elliptic_eq_neg_one_of_toNat_neg_untopD_eq_one
-- name    : GroundTheory.Global.Elliptic.eq_neg_one_of_toNat_neg_untopD_eq_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T23:39:39.441271+00:00
-- url     : https://prove2.me/theorems/9205085a-8bca-43a6-b9d1-fd4d1db8753f
-- title:
--   Elliptic: eq neg one of to Nat neg untop D eq one
-- statement:
--   The Elliptic construction uses the eq neg one of to Nat neg untop D eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/EllipticDegree.lean#L131-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/EllipticDegree.lean#L131-L138

import Mathlib
import Definitions.hex_7b.hex_fa.Def_GroundTheory_GlobalFields_ComplexMultiplication_EllipticFunctions
import Definitions.hex_d4.hex_8b.Def_GroundTheory_GlobalFields_ComplexMultiplication_EllipticConstant
import Definitions.hex_1d.hex_92.Def_GroundTheory_GlobalFields_ComplexMultiplication_EllipticRational
import Definitions.hex_33.hex_69.Def_GroundTheory_GlobalFields_ComplexMultiplication_Residue
import Definitions.hex_fb.hex_c8.Def_GroundTheory_GlobalFields_ComplexMultiplication_ResidueTheorem
import Definitions.hex_49.hex_96.Def_GroundTheory_GlobalFields_ComplexMultiplication_EllipticResidues
import Definitions.hex_e3.hex_d2.Def_GroundTheory_GlobalFields_ComplexMultiplication_EllipticDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Complex Filter Topology Set
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {L : PeriodPair}

theorem GroundTheory.Global.Elliptic.eq_neg_one_of_toNat_neg_untopD_eq_one {o : WithTop ℤ} (h : (-(o.untopD 0)).toNat = 1) :
    o = ((-1 : ℤ) : WithTop ℤ) := by sorry
