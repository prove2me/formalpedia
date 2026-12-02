-- Prove2me | Theorems.hex_5a.hex_0b.Thm_Besicovitch_gramCertificates_pLower_5
-- name    : Besicovitch.gramCertificates_pLower_5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:05:50.422583+00:00
-- url     : https://prove2.me/theorems/5a0be218-bf0f-592d-b3e5-1ffd35207c36
-- title:
--   Besicovitch: gram Certificates p Lower 5
-- statement:
--   The Besicovitch construction uses the gram Certificates p Lower 5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L364-L365
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L364-L365

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pLower_5 :
    (gramCertificates 5).pLower = 967 / 2500 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pLower_5
