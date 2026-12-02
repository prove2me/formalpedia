-- Prove2me | Theorems.hex_d7.hex_6b.Thm_Besicovitch_gramCertificates_pLower_17
-- name    : Besicovitch.gramCertificates_pLower_17
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:07:19.437745+00:00
-- url     : https://prove2.me/theorems/d76b97fd-7b78-5797-8349-b89a3b5b5c97
-- title:
--   Besicovitch: gram Certificates p Lower 17
-- statement:
--   The Besicovitch construction uses the gram Certificates p Lower 17 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L508-L509
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L508-L509

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pLower_17 :
    (gramCertificates 17).pLower = 7 / 10 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pLower_17
