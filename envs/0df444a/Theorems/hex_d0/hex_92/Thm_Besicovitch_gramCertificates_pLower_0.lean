-- Prove2me | Theorems.hex_d0.hex_92.Thm_Besicovitch_gramCertificates_pLower_0
-- name    : Besicovitch.gramCertificates_pLower_0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:05:26.12682+00:00
-- url     : https://prove2.me/theorems/d0924a2e-d441-5796-81b6-16a6e8d2ac89
-- title:
--   Besicovitch: gram Certificates p Lower 0
-- statement:
--   The Besicovitch construction uses the gram Certificates p Lower 0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L304-L305
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L304-L305

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pLower_0 :
    (gramCertificates 0).pLower = 967 / 2500 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pLower_0
