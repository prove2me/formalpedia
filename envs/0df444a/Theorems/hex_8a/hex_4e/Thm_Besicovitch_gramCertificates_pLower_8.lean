-- Prove2me | Theorems.hex_8a.hex_4e.Thm_Besicovitch_gramCertificates_pLower_8
-- name    : Besicovitch.gramCertificates_pLower_8
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:06:11.637589+00:00
-- url     : https://prove2.me/theorems/8a4e228f-f86b-5304-b067-e791e12afb2a
-- title:
--   Besicovitch: gram Certificates p Lower 8
-- statement:
--   The Besicovitch construction uses the gram Certificates p Lower 8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L400-L401
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L400-L401

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pLower_8 :
    (gramCertificates 8).pLower = 1 / 2 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pLower_8
