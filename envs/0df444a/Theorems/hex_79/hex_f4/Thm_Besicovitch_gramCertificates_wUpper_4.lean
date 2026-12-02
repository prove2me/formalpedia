-- Prove2me | Theorems.hex_79.hex_f4.Thm_Besicovitch_gramCertificates_wUpper_4
-- name    : Besicovitch.gramCertificates_wUpper_4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:05:47.182753+00:00
-- url     : https://prove2.me/theorems/79f4c618-6753-5fe6-8d4b-cffe94c6faf1
-- title:
--   Besicovitch: gram Certificates w Upper 4
-- statement:
--   The Besicovitch construction uses the gram Certificates w Upper 4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L361-L362
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L361-L362

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wUpper_4 :
    (gramCertificates 4).wUpper = 4 / 5 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wUpper_4
