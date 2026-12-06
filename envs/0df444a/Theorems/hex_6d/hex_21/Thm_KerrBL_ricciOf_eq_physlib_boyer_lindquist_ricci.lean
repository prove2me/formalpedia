-- Prove2me | Theorems.hex_6d.hex_21.Thm_KerrBL_ricciOf_eq_physlib_boyer_lindquist_ricci
-- name    : KerrBL.ricciOf_eq_physlib_boyer_lindquist_ricci
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T02:20:40.063058+00:00
-- url     : https://prove2.me/theorems/6d21ed0c-c433-581b-91dc-be5ecc8df6ec
-- title:
--   Atlas and Physlib agree on the Boyer–Lindquist Ricci tensor
-- statement:
--   At any regular Boyer–Lindquist chart point, the KerrBL Ricci component computed from the registered Kerr metric and inverse agrees with the corresponding Physlib component for the same mass and spin. A proof can compare the metric components and their inverses on the open regular chart, pass equality through coordinate derivatives, and match the index order in the Ricci contraction.
-- source:
--   Müller and Grave, Catalogue of Spacetimes, https://arxiv.org/abs/0904.4184 , Boyer–Lindquist Kerr form. The compared implementations are used in https://prove2.me/theorems/5205f4b2-8cf7-4611-83b3-f950df3e03a9 and https://prove2.me/theorems/e1b27a51-1c5f-423e-9056-0b7f219e45b0 .

import Definitions.hex_8b.hex_21.Def_KerrBL_Kerr_Metric
import Definitions.hex_10.hex_12.Def_PhyslibKerrCoordinates
open KerrBL GeneralRelativity GeneralRelativity.Kerr

theorem KerrBL.ricciOf_eq_physlib_boyer_lindquist_ricci
    (M a : ℝ) (x : Pt) (hx : RegKerr M a x) (b d : Fin 4) :
    ricciOf (gKerr M a) (giKerr M a) b d x =
      ((⟨M, a⟩ : KerrSpacetime).toCoordinateMetric).ricciTensor x b d := by sorry
