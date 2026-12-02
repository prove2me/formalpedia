-- Prove2me | Theorems.hex_66.hex_d2.Thm_Besicovitch_gramCertificates_wLower_10
-- name    : Besicovitch.gramCertificates_wLower_10
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:06:28.49633+00:00
-- url     : https://prove2.me/theorems/66d24b1a-f58b-5f8b-adba-ceb4de0b4da7
-- title:
--   Besicovitch: gram Certificates w Lower 10
-- statement:
--   The Besicovitch construction uses the gram Certificates w Lower 10 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L430-L431
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L430-L431

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wLower_10 :
    (gramCertificates 10).wLower = 3 / 4 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wLower_10
