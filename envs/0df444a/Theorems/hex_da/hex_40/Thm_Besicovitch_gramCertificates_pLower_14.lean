-- Prove2me | Theorems.hex_da.hex_40.Thm_Besicovitch_gramCertificates_pLower_14
-- name    : Besicovitch.gramCertificates_pLower_14
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:06:56.021203+00:00
-- url     : https://prove2.me/theorems/da40f949-c2c8-5d1a-be5f-64566324c7b9
-- title:
--   Besicovitch: gram Certificates p Lower 14
-- statement:
--   The Besicovitch construction uses the gram Certificates p Lower 14 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L472-L473
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L472-L473

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pLower_14 :
    (gramCertificates 14).pLower = 3 / 5 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pLower_14
