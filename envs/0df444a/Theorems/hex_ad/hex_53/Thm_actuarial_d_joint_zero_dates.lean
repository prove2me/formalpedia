-- Prove2me | Theorems.hex_ad.hex_53.Thm_actuarial_d_joint_zero_dates
-- name    : actuarial_d_joint_zero_dates
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-13T07:02:06.549974+00:00
-- url     : https://prove2.me/theorems/ad53fc23-656c-4e2e-9a9d-fcc98c594616
-- title:
--   Empty joint-life payment schedule
-- statement:
--   Empty joint-life payment schedule. No payments can arise when the annuity term has no instalment dates. The settlement date, survivor entitlement, financial discount and relevant joint-law assumptions are those declared in the formal model.
--
--   Mathematical relation:
--
--   $$
--   a_{xy;n=0}=0
--   $$
-- source:
--   Originally derived two-life finite-grid definition or theorem, motivated by S. David Promislow (2015), Fundamentals of Actuarial Mathematics, third edition, Chapter 10, Section 10.6, p. 150. The published reference supplies actuarial context, while the formal statement and joint-law conventions are new. https://www.oreilly.com/library/view/fundamentals-of-actuarial/9781118782521/

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_2e.hex_20.Def_actuarial_d_annValue
import Definitions.hex_03.hex_92.Def_actuarial_d_annPath
import Definitions.hex_48.hex_92.Def_actuarial_d_annX
import Definitions.hex_38.hex_a4.Def_actuarial_d_annY
import Definitions.hex_d0.hex_47.Def_actuarial_d_annJoint
import Definitions.hex_c6.hex_a8.Def_actuarial_d_annLast
import Definitions.hex_2c.hex_e7.Def_actuarial_d_annRev
import Definitions.hex_ee.hex_00.Def_actuarial_d_annMemberSpouse

open ActuarialJointD

theorem actuarial_d_joint_zero_dates (h n : ℕ) (p : ℕ → ℕ → ℝ) (d b : ℕ → ℝ) : annJoint h 0 p d b = 0 := by sorry
