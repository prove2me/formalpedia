-- Prove2me | Theorems.hex_71.hex_0e.Thm_Besicovitch_gramCertificates_wLower_26
-- name    : Besicovitch.gramCertificates_wLower_26
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:08:47.810634+00:00
-- url     : https://prove2.me/theorems/710e876a-4ded-52a3-9e48-c8d1b087426e
-- title:
--   Besicovitch: gram Certificates w Lower 26
-- statement:
--   The Besicovitch construction uses the gram Certificates w Lower 26 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L622-L623
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L622-L623

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wLower_26 :
    (gramCertificates 26).wLower = 9 / 10 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wLower_26
