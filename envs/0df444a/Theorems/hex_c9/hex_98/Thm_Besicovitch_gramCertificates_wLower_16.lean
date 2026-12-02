-- Prove2me | Theorems.hex_c9.hex_98.Thm_Besicovitch_gramCertificates_wLower_16
-- name    : Besicovitch.gramCertificates_wLower_16
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:07:14.628211+00:00
-- url     : https://prove2.me/theorems/c998e89f-12da-5311-a169-191f5e12f332
-- title:
--   Besicovitch: gram Certificates w Lower 16
-- statement:
--   The Besicovitch construction uses the gram Certificates w Lower 16 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L502-L503
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L502-L503

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wLower_16 :
    (gramCertificates 16).wLower = 9 / 10 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wLower_16
