-- Prove2me | Theorems.hex_92.hex_be.Thm_Besicovitch_gramCertificates_pLower_13
-- name    : Besicovitch.gramCertificates_pLower_13
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:06:45.731185+00:00
-- url     : https://prove2.me/theorems/92be0571-db3b-5069-a1c0-33f1c69cc33c
-- title:
--   Besicovitch: gram Certificates p Lower 13
-- statement:
--   The Besicovitch construction uses the gram Certificates p Lower 13 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L460-L461
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L460-L461

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pLower_13 :
    (gramCertificates 13).pLower = 3 / 5 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pLower_13
