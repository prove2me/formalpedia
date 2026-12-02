-- Prove2me | Theorems.hex_52.hex_ba.Thm_Besicovitch_gramCertificates_pUpper_27
-- name    : Besicovitch.gramCertificates_pUpper_27
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:08:54.594497+00:00
-- url     : https://prove2.me/theorems/52badcba-4ee3-5c29-8598-0d16a8791113
-- title:
--   Besicovitch: gram Certificates p Upper 27
-- statement:
--   The Besicovitch construction uses the gram Certificates p Upper 27 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L631-L632
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L631-L632

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pUpper_27 :
    (gramCertificates 27).pUpper = 13 / 20 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pUpper_27
