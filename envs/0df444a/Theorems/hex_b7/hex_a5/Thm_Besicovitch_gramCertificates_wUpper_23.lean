-- Prove2me | Theorems.hex_b7.hex_a5.Thm_Besicovitch_gramCertificates_wUpper_23
-- name    : Besicovitch.gramCertificates_wUpper_23
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:08:12.219922+00:00
-- url     : https://prove2.me/theorems/b7a50e9d-eac6-598e-b5fd-3d2f4cf9e66e
-- title:
--   Besicovitch: gram Certificates w Upper 23
-- statement:
--   The Besicovitch construction uses the gram Certificates w Upper 23 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L589-L590
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L589-L590

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wUpper_23 :
    (gramCertificates 23).wUpper = 1 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wUpper_23
