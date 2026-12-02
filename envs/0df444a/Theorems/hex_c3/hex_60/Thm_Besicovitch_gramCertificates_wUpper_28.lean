-- Prove2me | Theorems.hex_c3.hex_60.Thm_Besicovitch_gramCertificates_wUpper_28
-- name    : Besicovitch.gramCertificates_wUpper_28
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:09:04.368382+00:00
-- url     : https://prove2.me/theorems/c3600b63-2345-551b-8b62-6895b6712dc3
-- title:
--   Besicovitch: gram Certificates w Upper 28
-- statement:
--   The Besicovitch construction uses the gram Certificates w Upper 28 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L649-L650
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L649-L650

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wUpper_28 :
    (gramCertificates 28).wUpper = 7 / 10 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wUpper_28
