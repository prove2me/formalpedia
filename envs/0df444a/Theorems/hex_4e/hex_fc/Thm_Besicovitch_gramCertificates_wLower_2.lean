-- Prove2me | Theorems.hex_4e.hex_fc.Thm_Besicovitch_gramCertificates_wLower_2
-- name    : Besicovitch.gramCertificates_wLower_2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:05:41.936852+00:00
-- url     : https://prove2.me/theorems/4efc7746-5525-5769-bf51-6df6366836dd
-- title:
--   Besicovitch: gram Certificates w Lower 2
-- statement:
--   The Besicovitch construction uses the gram Certificates w Lower 2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L334-L335
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L334-L335

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wLower_2 :
    (gramCertificates 2).wLower = 3 / 5 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wLower_2
