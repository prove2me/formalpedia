-- Prove2me | Theorems.hex_b9.hex_3b.Thm_Besicovitch_gramCertificates_pUpper_22
-- name    : Besicovitch.gramCertificates_pUpper_22
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:08:04.271402+00:00
-- url     : https://prove2.me/theorems/b93b2c5b-3149-5b12-b398-496ab1f32bb9
-- title:
--   Besicovitch: gram Certificates p Upper 22
-- statement:
--   The Besicovitch construction uses the gram Certificates p Upper 22 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L571-L572
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L571-L572

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pUpper_22 :
    (gramCertificates 22).pUpper = 4 / 5 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pUpper_22
