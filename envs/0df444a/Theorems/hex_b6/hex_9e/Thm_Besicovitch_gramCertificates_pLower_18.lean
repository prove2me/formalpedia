-- Prove2me | Theorems.hex_b6.hex_9e.Thm_Besicovitch_gramCertificates_pLower_18
-- name    : Besicovitch.gramCertificates_pLower_18
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:07:25.406024+00:00
-- url     : https://prove2.me/theorems/b69edba0-749a-5e44-b9bf-fabf66969143
-- title:
--   Besicovitch: gram Certificates p Lower 18
-- statement:
--   The Besicovitch construction uses the gram Certificates p Lower 18 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L520-L521
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L520-L521

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pLower_18 :
    (gramCertificates 18).pLower = 7 / 10 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pLower_18
