-- Prove2me | Theorems.hex_50.hex_b0.Thm_Besicovitch_gramCertificates_pUpper_29
-- name    : Besicovitch.gramCertificates_pUpper_29
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:09:07.097258+00:00
-- url     : https://prove2.me/theorems/50b0699f-7ce9-542a-b52e-706f844fca24
-- title:
--   Besicovitch: gram Certificates p Upper 29
-- statement:
--   The Besicovitch construction uses the gram Certificates p Upper 29 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L655-L656
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L655-L656

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pUpper_29 :
    (gramCertificates 29).pUpper = 7 / 10 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pUpper_29
