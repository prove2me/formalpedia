-- Prove2me | Theorems.hex_8c.hex_3a.Thm_Besicovitch_gramCertificates_pUpper_28
-- name    : Besicovitch.gramCertificates_pUpper_28
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:09:03.050004+00:00
-- url     : https://prove2.me/theorems/8c3ab03b-fe1e-544d-bf97-64bb1984725d
-- title:
--   Besicovitch: gram Certificates p Upper 28
-- statement:
--   The Besicovitch construction uses the gram Certificates p Upper 28 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L643-L644
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L643-L644

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pUpper_28 :
    (gramCertificates 28).pUpper = 13 / 20 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pUpper_28
