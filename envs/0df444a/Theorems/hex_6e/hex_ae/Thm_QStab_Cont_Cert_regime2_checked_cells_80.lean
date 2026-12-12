-- Prove2me | Theorems.hex_6e.hex_ae.Thm_QStab_Cont_Cert_regime2_checked_cells_80
-- name    : QStab.Cont.Cert.regime2_checked_cells_80
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T01:04:49.450967+00:00
-- url     : https://prove2.me/theorems/6eae9d34-37c2-52f8-a2d5-0ef6aecb7a5d
-- title:
--   Half-order continuation certificate (cells 80)
-- statement:
--   The interval checker for the half-order crossing rigidity conditions returns true for each correlation cell listed in the theorem. Cell endpoints have the form $1/4 + 29m/25600$, with integer grid indices $m$.
-- source:
--   Javanmard, Mirrokni and Woodruff, arXiv:2612.11578, Lemma 4.12 and Appendix D.2. Lean source: https://github.com/google-research/symmetric-q-stability-lean/tree/v1.0.0/browse/QStab/Stage2/Cont/Cert (Apache-2.0).

import Definitions.hex_d8.hex_81.Def_SymQStabRegime2CertificateData
open QStab.Cont.Cert.Iv

theorem QStab.Cont.Cert.regime2_checked_cells_80 :
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 184 188 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 188 192 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 192 196 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 196 200 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 200 204 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 204 208 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 208 212 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 212 216 = true) := by
  sorry
