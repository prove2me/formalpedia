-- Prove2me | Theorems.hex_c5.hex_8a.Thm_Besicovitch_gramCertificates_wUpper_15
-- name    : Besicovitch.gramCertificates_wUpper_15
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:07:10.015844+00:00
-- url     : https://prove2.me/theorems/c58a6298-73a4-543f-97ee-83a15a0187a7
-- title:
--   Besicovitch: gram Certificates w Upper 15
-- statement:
--   The Besicovitch construction uses the gram Certificates w Upper 15 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L493-L494
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L493-L494

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wUpper_15 :
    (gramCertificates 15).wUpper = 9 / 10 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wUpper_15
