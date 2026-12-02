-- Prove2me | Theorems.hex_d7.hex_12.Thm_Besicovitch_gramCertificates_wLower_3
-- name    : Besicovitch.gramCertificates_wLower_3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:05:43.981161+00:00
-- url     : https://prove2.me/theorems/d71298e1-f40a-5e79-bdae-d105036d24ce
-- title:
--   Besicovitch: gram Certificates w Lower 3
-- statement:
--   The Besicovitch construction uses the gram Certificates w Lower 3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L346-L347
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L346-L347

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wLower_3 :
    (gramCertificates 3).wLower = 7 / 10 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wLower_3
