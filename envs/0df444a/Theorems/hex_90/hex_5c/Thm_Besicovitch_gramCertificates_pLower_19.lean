-- Prove2me | Theorems.hex_90.hex_5c.Thm_Besicovitch_gramCertificates_pLower_19
-- name    : Besicovitch.gramCertificates_pLower_19
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:07:31.42802+00:00
-- url     : https://prove2.me/theorems/905c941c-394f-5bac-9a5a-1673e8d5675f
-- title:
--   Besicovitch: gram Certificates p Lower 19
-- statement:
--   The Besicovitch construction uses the gram Certificates p Lower 19 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L532-L533
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L532-L533

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pLower_19 :
    (gramCertificates 19).pLower = 7 / 10 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pLower_19
