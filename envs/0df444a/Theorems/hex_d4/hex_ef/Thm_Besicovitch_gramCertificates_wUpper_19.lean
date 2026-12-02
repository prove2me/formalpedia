-- Prove2me | Theorems.hex_d4.hex_ef.Thm_Besicovitch_gramCertificates_wUpper_19
-- name    : Besicovitch.gramCertificates_wUpper_19
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:07:47.074828+00:00
-- url     : https://prove2.me/theorems/d4ef5cc5-233f-507e-88d2-648117bd0003
-- title:
--   Besicovitch: gram Certificates w Upper 19
-- statement:
--   The Besicovitch construction uses the gram Certificates w Upper 19 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L541-L542
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L541-L542

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wUpper_19 :
    (gramCertificates 19).wUpper = 9 / 10 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wUpper_19
