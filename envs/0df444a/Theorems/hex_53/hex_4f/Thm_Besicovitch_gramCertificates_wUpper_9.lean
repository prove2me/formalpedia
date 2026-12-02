-- Prove2me | Theorems.hex_53.hex_4f.Thm_Besicovitch_gramCertificates_wUpper_9
-- name    : Besicovitch.gramCertificates_wUpper_9
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:06:25.357632+00:00
-- url     : https://prove2.me/theorems/534faa6d-2774-5301-b924-82d92aadec93
-- title:
--   Besicovitch: gram Certificates w Upper 9
-- statement:
--   The Besicovitch construction uses the gram Certificates w Upper 9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L421-L422
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L421-L422

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wUpper_9 :
    (gramCertificates 9).wUpper = 3 / 4 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wUpper_9
