-- Prove2me | Theorems.hex_c3.hex_5f.Thm_actuarial_d_neither_complement
-- name    : actuarial_d_neither_complement
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-13T06:55:28.359596+00:00
-- url     : https://prove2.me/theorems/c35fe4a3-da65-4e18-bb38-81e27541ed33
-- title:
--   Neither-survives complement
-- statement:
--   Neither-survives complement. Complete extinction is complementary to last-survivor entitlement. The settlement date, survivor entitlement, financial discount and relevant joint-law assumptions are those declared in the formal model.
--
--   Mathematical relation:
--
--   $$
--   I_{\text{neither}}=1-I_{\text{last}}
--   $$
-- source:
--   Originally derived two-life finite-grid definition or theorem, motivated by S. David Promislow (2015), Fundamentals of Actuarial Mathematics, third edition, Chapter 10, Section 10.2, p. 144. The published reference supplies actuarial context, while the formal statement and joint-law conventions are new. https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_a9.hex_1b.Def_actuarial_d_alive
import Definitions.hex_3e.hex_32.Def_actuarial_d_dead
import Definitions.hex_5b.hex_cd.Def_actuarial_d_both
import Definitions.hex_03.hex_8b.Def_actuarial_d_onlyX
import Definitions.hex_72.hex_df.Def_actuarial_d_onlyY
import Definitions.hex_1f.hex_f5.Def_actuarial_d_neither
import Definitions.hex_ad.hex_02.Def_actuarial_d_last

open ActuarialJointD

theorem actuarial_d_neither_complement (i j t : ℕ) : neither i j t = 1 - last i j t := by sorry
