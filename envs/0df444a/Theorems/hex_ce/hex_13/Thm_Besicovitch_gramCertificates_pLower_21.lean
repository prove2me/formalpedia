-- Prove2me | Theorems.hex_ce.hex_13.Thm_Besicovitch_gramCertificates_pLower_21
-- name    : Besicovitch.gramCertificates_pLower_21
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:07:54.160996+00:00
-- url     : https://prove2.me/theorems/ce130fb2-29d7-5b00-8ccb-fb4c5a466f29
-- title:
--   Besicovitch: gram Certificates p Lower 21
-- statement:
--   The Besicovitch construction uses the gram Certificates p Lower 21 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L556-L557
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L556-L557

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pLower_21 :
    (gramCertificates 21).pLower = 3 / 4 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pLower_21
