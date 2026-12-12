-- Prove2me | Theorems.hex_89.hex_c5.Thm_QStab_Cont_Cert_regime2_checked_cells_72
-- name    : QStab.Cont.Cert.regime2_checked_cells_72
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T01:04:49.036229+00:00
-- url     : https://prove2.me/theorems/89c5b9b0-8a17-5f39-a9d7-c06cd86128cd
-- title:
--   Half-order continuation certificate (cells 72)
-- statement:
--   The interval checker for the half-order crossing rigidity conditions returns true for each correlation cell listed in the theorem. Cell endpoints have the form $1/4 + 29m/25600$, with integer grid indices $m$.
-- source:
--   Javanmard, Mirrokni and Woodruff, arXiv:2612.11578, Lemma 4.12 and Appendix D.2. Lean source: https://github.com/google-research/symmetric-q-stability-lean/tree/v1.0.0/browse/QStab/Stage2/Cont/Cert (Apache-2.0).

import Definitions.hex_d8.hex_81.Def_SymQStabRegime2CertificateData
open QStab.Cont.Cert.Iv

theorem QStab.Cont.Cert.regime2_checked_cells_72 :
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 152 156 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 156 160 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 160 164 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 164 168 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 168 172 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 172 176 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 176 180 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 180 184 = true) := by
  sorry
