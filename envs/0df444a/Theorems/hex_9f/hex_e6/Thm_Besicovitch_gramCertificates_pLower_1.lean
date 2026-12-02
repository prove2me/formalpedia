-- Prove2me | Theorems.hex_9f.hex_e6.Thm_Besicovitch_gramCertificates_pLower_1
-- name    : Besicovitch.gramCertificates_pLower_1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:05:26.295744+00:00
-- url     : https://prove2.me/theorems/9fe6366c-8555-56fd-ac45-3525b5216339
-- title:
--   Besicovitch: gram Certificates p Lower 1
-- statement:
--   The Besicovitch construction uses the gram Certificates p Lower 1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L316-L317
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L316-L317

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pLower_1 :
    (gramCertificates 1).pLower = 967 / 2500 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pLower_1
