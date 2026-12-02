-- Prove2me | Theorems.hex_6a.hex_d3.Thm_Besicovitch_gramCertificates_pLower_29
-- name    : Besicovitch.gramCertificates_pLower_29
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:09:06.456398+00:00
-- url     : https://prove2.me/theorems/6ad32d9b-3d52-5ae1-b38c-1f1c2f7c8368
-- title:
--   Besicovitch: gram Certificates p Lower 29
-- statement:
--   The Besicovitch construction uses the gram Certificates p Lower 29 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L652-L653
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L652-L653

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pLower_29 :
    (gramCertificates 29).pLower = 13 / 20 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pLower_29
