-- Prove2me | Theorems.hex_59.hex_a2.Thm_Besicovitch_gramCertificates_wUpper_3
-- name    : Besicovitch.gramCertificates_wUpper_3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:05:44.663262+00:00
-- url     : https://prove2.me/theorems/59a28870-cac0-5453-85a3-7f1fc000e9d4
-- title:
--   Besicovitch: gram Certificates w Upper 3
-- statement:
--   The Besicovitch construction uses the gram Certificates w Upper 3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L349-L350
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L349-L350

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wUpper_3 :
    (gramCertificates 3).wUpper = 3 / 4 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wUpper_3
