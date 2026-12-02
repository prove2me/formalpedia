-- Prove2me | Theorems.hex_5b.hex_43.Thm_Besicovitch_gramCertificates_pLower_26
-- name    : Besicovitch.gramCertificates_pLower_26
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:08:46.739152+00:00
-- url     : https://prove2.me/theorems/5b43e55d-9913-5595-b495-7cbf2150f8cc
-- title:
--   Besicovitch: gram Certificates p Lower 26
-- statement:
--   The Besicovitch construction uses the gram Certificates p Lower 26 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L616-L617
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L616-L617

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pLower_26 :
    (gramCertificates 26).pLower = 9 / 10 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pLower_26
