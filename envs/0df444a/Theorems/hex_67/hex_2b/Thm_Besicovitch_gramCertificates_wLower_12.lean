-- Prove2me | Theorems.hex_67.hex_2b.Thm_Besicovitch_gramCertificates_wLower_12
-- name    : Besicovitch.gramCertificates_wLower_12
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:06:44.311748+00:00
-- url     : https://prove2.me/theorems/672bff21-6039-5ee1-b5fe-3ff8329d35dc
-- title:
--   Besicovitch: gram Certificates w Lower 12
-- statement:
--   The Besicovitch construction uses the gram Certificates w Lower 12 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L454-L455
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L454-L455

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wLower_12 :
    (gramCertificates 12).wLower = 9 / 10 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wLower_12
