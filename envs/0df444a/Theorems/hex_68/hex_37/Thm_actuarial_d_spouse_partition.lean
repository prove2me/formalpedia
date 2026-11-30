-- Prove2me | Theorems.hex_68.hex_37.Thm_actuarial_d_spouse_partition
-- name    : actuarial_d_spouse_partition
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-13T06:54:12.588775+00:00
-- url     : https://prove2.me/theorems/68378d31-f3d7-4d2e-a660-89e80d487e4d
-- title:
--   Spouse occupation partition
-- statement:
--   Spouse occupation partition. A surviving spouse has either a surviving or deceased member. The settlement date, survivor entitlement, financial discount and relevant joint-law assumptions are those declared in the formal model.
--
--   Mathematical relation:
--
--   $$
--   I_y=I_{\text{both}}+I_{\text{y only}}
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

theorem actuarial_d_spouse_partition (i j t : ℕ) : alive j t = both i j t + onlyY i j t := by sorry
