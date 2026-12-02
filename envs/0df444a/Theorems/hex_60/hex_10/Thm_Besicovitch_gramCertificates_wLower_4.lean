-- Prove2me | Theorems.hex_60.hex_10.Thm_Besicovitch_gramCertificates_wLower_4
-- name    : Besicovitch.gramCertificates_wLower_4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:05:46.642134+00:00
-- url     : https://prove2.me/theorems/6010c658-2c0b-529b-b340-2a6e2205f285
-- title:
--   Besicovitch: gram Certificates w Lower 4
-- statement:
--   The Besicovitch construction uses the gram Certificates w Lower 4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L358-L359
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L358-L359

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wLower_4 :
    (gramCertificates 4).wLower = 3 / 4 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wLower_4
