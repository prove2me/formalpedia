-- Prove2me | Theorems.hex_a6.hex_02.Thm_Besicovitch_gramCertificates_wLower_23
-- name    : Besicovitch.gramCertificates_wLower_23
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:08:11.461894+00:00
-- url     : https://prove2.me/theorems/a60229fb-51f6-59b3-b7a2-83ed4995369a
-- title:
--   Besicovitch: gram Certificates w Lower 23
-- statement:
--   The Besicovitch construction uses the gram Certificates w Lower 23 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L586-L587
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L586-L587

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wLower_23 :
    (gramCertificates 23).wLower = 9 / 10 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wLower_23
