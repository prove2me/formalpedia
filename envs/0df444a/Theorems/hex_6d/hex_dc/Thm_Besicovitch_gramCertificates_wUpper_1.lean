-- Prove2me | Theorems.hex_6d.hex_dc.Thm_Besicovitch_gramCertificates_wUpper_1
-- name    : Besicovitch.gramCertificates_wUpper_1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:05:31.371036+00:00
-- url     : https://prove2.me/theorems/6ddce3a1-ba1e-5a4c-978a-9cd6dfc74182
-- title:
--   Besicovitch: gram Certificates w Upper 1
-- statement:
--   The Besicovitch construction uses the gram Certificates w Upper 1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L325-L326
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L325-L326

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wUpper_1 :
    (gramCertificates 1).wUpper = 3 / 5 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wUpper_1
