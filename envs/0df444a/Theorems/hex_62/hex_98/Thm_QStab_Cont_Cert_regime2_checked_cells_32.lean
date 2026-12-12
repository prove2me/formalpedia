-- Prove2me | Theorems.hex_62.hex_98.Thm_QStab_Cont_Cert_regime2_checked_cells_32
-- name    : QStab.Cont.Cert.regime2_checked_cells_32
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T01:04:50.249063+00:00
-- url     : https://prove2.me/theorems/6298b577-cb15-5e8c-93c4-d4af9ecf7f13
-- title:
--   Half-order continuation certificate (cells 32)
-- statement:
--   The interval checker for the half-order crossing rigidity conditions returns true for each correlation cell listed in the theorem. Cell endpoints have the form $1/4 + 29m/25600$, with integer grid indices $m$.
-- source:
--   Javanmard, Mirrokni and Woodruff, arXiv:2612.11578, Lemma 4.12 and Appendix D.2. Lean source: https://github.com/google-research/symmetric-q-stability-lean/tree/v1.0.0/browse/QStab/Stage2/Cont/Cert (Apache-2.0).

import Definitions.hex_d8.hex_81.Def_SymQStabRegime2CertificateData
open QStab.Cont.Cert.Iv

theorem QStab.Cont.Cert.regime2_checked_cells_32 :
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 54 56 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 56 58 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 58 60 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 60 62 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 62 64 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 64 66 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 66 68 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 68 70 = true) := by
  sorry
