-- Prove2me | Theorems.hex_87.hex_fb.Thm_HsVirial_signed_connected_ledger_eq_nbc_tree_ledger
-- name    : HsVirial.signed_connected_ledger_eq_nbc_tree_ledger
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:23:10.809019+00:00
-- url     : https://prove2.me/theorems/87fb1759-adbb-5456-928d-8703ed25ed27
-- title:
--   Hs Virial: signed connected ledger eq nbc tree ledger
-- statement:
--   The Hs Virial construction uses the signed connected ledger eq nbc tree ledger property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCVolume.lean#L338-L342
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCVolume.lean#L338-L342

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Definitions.hex_44.hex_59.Def_NBCVolume
set_option autoImplicit true
open HsVirial

theorem HsVirial.signed_connected_ledger_eq_nbc_tree_ledger {A : Type}
    (P : NBCPairing A) :
    signedConnectedLedger P.all P.size =
      nbcTreeLedger P.good P.size := by sorry
