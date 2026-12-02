-- Prove2me | Theorems.hex_4c.hex_d4.Thm_Besicovitch_gramCertificates_wUpper_29
-- name    : Besicovitch.gramCertificates_wUpper_29
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:09:09.761167+00:00
-- url     : https://prove2.me/theorems/4cd48619-67b8-5d1f-b4d9-8e8989c6e74a
-- title:
--   Besicovitch: gram Certificates w Upper 29
-- statement:
--   The Besicovitch construction uses the gram Certificates w Upper 29 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L661-L662
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L661-L662

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wUpper_29 :
    (gramCertificates 29).wUpper = 7 / 10 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wUpper_29
