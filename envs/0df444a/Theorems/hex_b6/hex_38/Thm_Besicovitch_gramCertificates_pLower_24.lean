-- Prove2me | Theorems.hex_b6.hex_38.Thm_Besicovitch_gramCertificates_pLower_24
-- name    : Besicovitch.gramCertificates_pLower_24
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:08:29.315783+00:00
-- url     : https://prove2.me/theorems/b6387caa-5876-5368-ae52-96328c6cc3c8
-- title:
--   Besicovitch: gram Certificates p Lower 24
-- statement:
--   The Besicovitch construction uses the gram Certificates p Lower 24 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L592-L593
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L592-L593

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pLower_24 :
    (gramCertificates 24).pLower = 4 / 5 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pLower_24
