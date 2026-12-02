-- Prove2me | Theorems.hex_a7.hex_89.Thm_Besicovitch_gramCertificates_pLower_25
-- name    : Besicovitch.gramCertificates_pLower_25
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:08:37.14843+00:00
-- url     : https://prove2.me/theorems/a7895d5a-882d-522a-9c48-875279f33412
-- title:
--   Besicovitch: gram Certificates p Lower 25
-- statement:
--   The Besicovitch construction uses the gram Certificates p Lower 25 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L604-L605
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L604-L605

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pLower_25 :
    (gramCertificates 25).pLower = 4 / 5 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pLower_25
