-- Prove2me | Theorems.hex_7e.hex_8e.Thm_Besicovitch_gramCertificates_wLower_20
-- name    : Besicovitch.gramCertificates_wLower_20
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:07:53.057673+00:00
-- url     : https://prove2.me/theorems/7e8e6b66-3b0a-5af8-a95f-50fa3689ada3
-- title:
--   Besicovitch: gram Certificates w Lower 20
-- statement:
--   The Besicovitch construction uses the gram Certificates w Lower 20 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L550-L551
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L550-L551

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wLower_20 :
    (gramCertificates 20).wLower = 9 / 10 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wLower_20
