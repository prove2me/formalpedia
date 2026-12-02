-- Prove2me | Theorems.hex_c0.hex_6f.Thm_Besicovitch_gramCertificates_wUpper_20
-- name    : Besicovitch.gramCertificates_wUpper_20
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:07:53.660159+00:00
-- url     : https://prove2.me/theorems/c06f3606-5f4a-5f68-b1fd-59c7ba2d8023
-- title:
--   Besicovitch: gram Certificates w Upper 20
-- statement:
--   The Besicovitch construction uses the gram Certificates w Upper 20 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L553-L554
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L553-L554

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wUpper_20 :
    (gramCertificates 20).wUpper = 1 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wUpper_20
